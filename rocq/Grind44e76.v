Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 167). *)
Lemma NUM76X846 : 648181830 = 2 * 324090913 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
