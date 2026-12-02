Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 162). *)
Lemma NUM76X455 : 657479637 = 657479639 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
