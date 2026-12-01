Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 298). *)
Lemma NUM75X1723 : 247732363 = 247732365 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
