Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 207). *)
Lemma NUM76X818 : 299289319 = S 299289318.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
