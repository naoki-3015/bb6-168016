Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 287). *)
Lemma NUM76X252 : 115257758 = 115257760 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
