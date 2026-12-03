Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1047). *)
Lemma NUM78X4493 : 51762730 = 51762731 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
