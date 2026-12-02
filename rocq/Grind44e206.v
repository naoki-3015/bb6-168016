Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 284). *)
Lemma NUM76X446 : 119359517 = S 119359516.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
