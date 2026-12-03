Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 742). *)
Lemma NUM78X3132 : 227087650 = 227087651 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
