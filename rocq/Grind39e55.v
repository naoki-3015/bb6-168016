Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 59). *)
Lemma NUM71X92 : 129714787 = 129714789 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
