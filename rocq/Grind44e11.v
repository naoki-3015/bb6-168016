Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 108). *)
Lemma NUM76X349 : 6400829685 = 6400829687 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
