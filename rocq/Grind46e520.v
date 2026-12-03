Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 483). *)
Lemma NUM78X2670 : 914111608 = 914111610 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
