"""Check qualified names used for the independent Lean kernel audit."""
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from validators.lean_validator import extract_qualified_theorems


class LeanAuditScopes(unittest.TestCase):
    def test_anonymous_section_does_not_consume_next_namespace(self):
        raw, exported = extract_qualified_theorems("""
noncomputable section
namespace A
theorem first : True := by trivial
end A
end

namespace A
private theorem helper : True := by trivial
section
theorem second : True := by trivial
end
theorem third : True := by trivial
end A
""")
        self.assertEqual(raw, ["first", "helper", "second", "third"])
        self.assertEqual(exported, ["A.first", "A.second", "A.third"])
