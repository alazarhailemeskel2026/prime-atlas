"""Recreate Part I directly from a supplied Formal Conjectures source file.

This optional test does not fetch dependencies. It accepts only the specific
source revision whose hash is pinned below. See the proof package README.
"""
from hashlib import sha256
from pathlib import Path

REVISION = "e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88"
SOURCE = ("https://github.com/google-deepmind/formal-conjectures/blob/" +
          REVISION + "/FormalConjectures/ErdosProblems/1183.lean")
DIGEST = "db6b4d8a05a16c9bced8ff28646386f5801c07d543445059c2b050fef991f89e"


def comparison(path):
    src = Path(path).read_bytes().replace(b"\r\n", b"\n")
    if sha256(src).hexdigest() != DIGEST:
        raise ValueError("Expected the exact Formal Conjectures revision at " + SOURCE)
    lines = src.decode("utf8").splitlines(keepends=True)
    def take(start, end):
        return "".join(lines[start-1:end])
    # Outer namespace avoids a name collision with the project's own f.
    # Retain the copyright notice, both definitions and the exact goal.
    # Replace the imports and supply the answer and proof.
    answer = take(59, 59).split(":=")[0] + ":= fun n => (n : ℝ)\n"
    lean = (take(1, 15) + "\nimport Erdos1183PartI\n" +
            "-- Adapted for a local comparison from\n-- " + SOURCE + "\n" +
            "namespace QuestionCheck\n" + take(33, 51) + "\n" +
            "noncomputable " + answer + "\n" +
            take(74, 75) + "  exact _root_.Erdos1183.part_I\n\n" +
            "#print axioms erdos_1183.parts.i\n" +
            "end Erdos1183\nend QuestionCheck\n")
    return lean
