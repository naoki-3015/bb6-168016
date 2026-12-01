Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 122). *)
Lemma NUM74X681 : 1026216148 = 2 * 513108071 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
