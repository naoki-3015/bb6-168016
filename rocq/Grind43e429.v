Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 485). *)
Lemma NUM75X1937 : 61532371 = 2 * 24808870 + 11914631.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
