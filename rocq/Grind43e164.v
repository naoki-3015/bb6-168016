Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 246). *)
Lemma NUM75X2217 : 485291613 = 2 * 141464001 + 202363611.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
