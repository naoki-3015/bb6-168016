Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 786). *)
Lemma NUM78X4467 : 183666154 = 2 * 91833076 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
