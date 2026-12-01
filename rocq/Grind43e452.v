Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 505). *)
Lemma NUM75X1057 : 52587385 = 52587384 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
