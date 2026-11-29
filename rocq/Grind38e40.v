Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 45). *)
Lemma NUM70X386 : 735811771 = S 735811770.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
