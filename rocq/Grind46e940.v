Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 861). *)
Lemma NUM78X587 : 110958360 = 110958362 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
