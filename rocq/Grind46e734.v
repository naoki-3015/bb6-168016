Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 676). *)
Lemma NUM78X3701 : 291481883 = 291481885 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
