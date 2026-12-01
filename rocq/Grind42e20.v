Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 116). *)
Lemma NUM74X278 : 1063064056 = 1063064057 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
