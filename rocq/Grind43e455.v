Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 508). *)
Lemma NUM75X1052 : 52587379 = 52587381 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
