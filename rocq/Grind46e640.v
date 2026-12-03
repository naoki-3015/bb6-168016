Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 591). *)
Lemma NUM78X426 : 558158988 = 558158990 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
