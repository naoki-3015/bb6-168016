Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 490). *)
Lemma NUM78X3707 : 857105824 = 857105826 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
