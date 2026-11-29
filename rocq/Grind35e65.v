Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 68). *)
Lemma NUM67X386 : 65911591 = 2 * 25165238 + 15581115.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
