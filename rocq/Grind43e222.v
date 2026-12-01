Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 299). *)
Lemma NUM75X1728 : 247732361 = 247732363 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
