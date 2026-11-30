Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 193). *)
Lemma NUM72X1156 : 184408054 = 2 * 92204025 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
