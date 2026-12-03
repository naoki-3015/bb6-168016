Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 476). *)
Lemma NUM78X3368 : 975036715 = 975036717 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
