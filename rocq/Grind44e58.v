Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 150). *)
Lemma NUM76X449 : 896198671 = 2 * 119359516 + 657479639.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
