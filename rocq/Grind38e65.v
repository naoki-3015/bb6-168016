Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 68). *)
Lemma NUM70X369 : 145219796 = 145219798 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
