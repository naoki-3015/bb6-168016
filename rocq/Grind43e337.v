Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 401). *)
Lemma NUM75X1783 : 101497917 = 101497919 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
