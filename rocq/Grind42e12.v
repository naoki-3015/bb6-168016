Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 109). *)
Lemma NUM74X983 : 1237775645 = 2 * 618887821 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
