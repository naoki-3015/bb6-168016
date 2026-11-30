Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 47). *)
Lemma NUM71X152 : 226818868 = 2 * 113409430 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
