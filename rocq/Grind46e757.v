Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 697). *)
Lemma NUM78X2288 : 278759604 = S 278759603.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
