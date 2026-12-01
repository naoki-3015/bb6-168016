Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 528). *)
Lemma NUM75X1617 : 40985000 = 40985002 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
