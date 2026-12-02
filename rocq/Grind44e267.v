Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 339). *)
Lemma NUM76X810 : 42614556 = 2 * 21307277 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
