Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 598). *)
Lemma NUM78X4307 : 523282012 = 523282014 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
