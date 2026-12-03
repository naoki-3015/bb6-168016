Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 664). *)
Lemma NUM78X516 : 319405506 = 319405508 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
