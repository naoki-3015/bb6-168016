Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 959). *)
Lemma NUM78X429 : 68350841 = 68350843 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
