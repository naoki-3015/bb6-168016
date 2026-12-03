Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 731). *)
Lemma NUM78X3973 : 238836995 = 238836997 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
