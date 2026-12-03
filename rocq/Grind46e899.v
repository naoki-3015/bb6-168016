Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 824). *)
Lemma NUM78X2287 : 153400581 = S 153400580.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
