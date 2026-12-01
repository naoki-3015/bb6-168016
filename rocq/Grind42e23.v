Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 119). *)
Lemma NUM74X300 : 1063064056 = S 1063064055.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
