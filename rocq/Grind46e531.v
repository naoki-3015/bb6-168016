Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 493). *)
Lemma NUM78X3712 : 857105822 = 857105824 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
