Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 494). *)
Lemma NUM78X3713 : 857105820 = 857105822 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
