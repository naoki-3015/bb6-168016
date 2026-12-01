Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 468). *)
Lemma NUM75X1569 : 69700460 = 2 * 34850229 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
