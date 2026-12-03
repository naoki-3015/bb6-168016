Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 622). *)
Lemma NUM78X3694 : 426248378 = 426248379 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
