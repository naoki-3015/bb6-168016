Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 90). *)
Lemma NUM74X576 : 2126128116 = 2126128117 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
