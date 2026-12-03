Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 596). *)
Lemma NUM78X4301 : 523282016 = 523282018 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
