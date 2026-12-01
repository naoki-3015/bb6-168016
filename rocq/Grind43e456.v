Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 509). *)
Lemma NUM75X1053 : 52587377 = 52587379 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
