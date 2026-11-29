Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 83). *)
Lemma NUM70X388 : 53167448 = 53167450 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
