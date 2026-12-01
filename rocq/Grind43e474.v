Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 525). *)
Lemma NUM75X1564 : 40985006 = S 40985005.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
