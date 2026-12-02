Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 307). *)
Lemma NUM76X724 : 87464518 = 2 * 22424978 + 42614562.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
