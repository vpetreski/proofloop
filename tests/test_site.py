"""The site's model table orders models by line and version, never by a pinned list of ids."""

import unittest

from proofloop.cli import main  # noqa: F401  (the CLI imports cleanly)
from proofloop.site import model_order


class ModelOrder(unittest.TestCase):
    def test_line_then_newest_version(self):
        models = ["claude-haiku-5-5", "claude-sonnet-5-5", "claude-opus-5-5", "other-model",
                  "claude-sonnet-5-6", "claude-opus-5-6"]
        self.assertEqual(sorted(models, key=model_order),
                         ["claude-opus-5-6", "claude-opus-5-5", "claude-sonnet-5-6", "claude-sonnet-5-5",
                          "claude-haiku-5-5", "other-model"])


if __name__ == "__main__":
    unittest.main()
