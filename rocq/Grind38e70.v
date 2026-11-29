Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 72). *)
Lemma NUM70X375 : 145219792 = 145219794 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
