Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 207). *)
Lemma NUM74X649 : 93611616 = 2 * 46805806 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
