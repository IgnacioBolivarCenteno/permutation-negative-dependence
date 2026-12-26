"""Runs every check in its own process and stops at the first failure."""
import subprocess
import sys
import time
from pathlib import Path

STEPS = [("the numbers in the examples", "examples.py"),
         ("every step of the proof, one by one", "proof_steps.py"),
         ("the conjecture and the interval theorem, from the definition", "statement.py")]

if __name__ == "__main__":
    for title, program in STEPS:
        start = time.time()
        print(title, flush=True)
        if subprocess.run([sys.executable, "-I", str(Path(__file__).parent / program)]).returncode != 0:
            sys.exit("CHECK FAILED: " + program)
        print("  (%.1f s)" % (time.time() - start), flush=True)
    print("ALL CHECKS PASSED")
