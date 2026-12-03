Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 860). *)
Lemma NUM78X582 : 110958362 = 110958364 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
