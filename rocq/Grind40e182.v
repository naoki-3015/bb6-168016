Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 262). *)
Lemma NUM72X1051 : 45958802 = 2 * 15052700 + 15853402.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
