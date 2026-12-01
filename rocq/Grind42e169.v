Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 250). *)
Lemma NUM74X702 : 56853262 = S 56853261.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
