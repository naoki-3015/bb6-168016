Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 244). *)
Lemma NUM75X2215 : 485291615 = 485291617 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
